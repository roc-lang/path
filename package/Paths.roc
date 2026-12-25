

Paths := [].{

	Path := [
		Parts(List(Str)),
		Posix(PosixPath),
		Windows(WindowsPath),
	].{
		from_quote : Str -> Try(Path, [BadQuotedBytes(Str)])
		from_quote = |str| Ok(Parts([str]))

		join : List(Path) -> Path
		join = |paths| {
			if (paths.any(|path| path.is_windows() and path.is_posix())) crash "could not determine path type"
			if (paths.any(|path| path.is_windows())) return Windows(WindowsPath.join(paths))
			if (paths.any(|path| path.is_posix())) return Posix(PosixPath.join(paths))
			Parts(
				paths.map(
					|path| match path {
						Parts(par) => par
						_ => crash "can not happen"
					},
				).join(),
			)
		}

		windows : WindowsPath -> Path
		windows = |path| Windows(path)

		posix : PosixPath -> Path
		posix = |path| Posix(path)

		parts : List(Str) -> Path
		parts = |par| Parts(par)

		is_posix : Path -> Bool
		is_posix = |path|
			match path {
				Posix(_) => True
				_ => False
			}

		is_windows : Path -> Bool
		is_windows = |path|
			match path {
				Windows(_) => True
				_ => False
			}

		is_parts : Path -> Bool
		is_parts = |path|
			match path {
				Parts(_) => True
				_ => False
			}

		display : Path -> Str
		display = |path|
			match path {
				Parts(par) => Str.join_with(par, PosixPath.sep_str)
				Posix(pos) => pos.display()
				Windows(wind) => wind.display()
			}

		to_raw : Path -> [Parts(List(Str)), Posix(List(U8)), Windows(List(U16))]
		to_raw = |path|
			match path {
				Parts(par) => Parts(par)
				Posix(posix_path) => Posix(posix_path.to_raw())
				Windows(windows_path) => Windows(windows_path.to_raw())
			}

		from_raw : [Parts(List(Str)), Posix(List(U8)), Windows(List(U16))] -> Path
		from_raw = |path|
			match path {
				Parts(par) => Parts(par)
				Posix(bytes) => Posix(PosixPath.parse(bytes))
				Windows(u16s) => Windows(WindowsPath.parse(u16s))
			}

		is_eq : _
	}

	# https://ziglang.org/documentation/master/std/#std.fs.path.WindowsPath2
	WindowsPath := {
		kind : [UncAbsolute, DriveAbsolute],
		root : List(U16),
	}.{
		from_quote : Str -> Try(WindowsPath, [BadQuotedBytes(Str)])
		from_quote = |str| Ok({ kind: UncAbsolute, root: str_to_utf16(str) })

		sep : U8
		sep = '\\'

		sep_str : Str
		sep_str = "\\"

		parse : List(U16) -> WindowsPath
		parse = |u16s| { kind: UncAbsolute, root: u16s }

		join : List(Path) -> WindowsPath
		join = |_| crash "todo"

		to_raw : WindowsPath -> List(U16)
		to_raw = |path| path.root

		display : WindowsPath -> Str
		display = |path| Str.from_utf8_lossy(utf16_to_utf8_lossy(path.root))
	}

	PosixPath := [
		Absolute(List(U8)), # root has always at the start sep
		Relative(List(U8)),
	].{
		is_eq : _

		from_quote : Str -> Try(PosixPath, [BadQuotedBytes(Str)])
		from_quote = |str| Ok(parse(str.to_utf8()))

		sep : U8
		sep = '/'

		sep_str : Str
		sep_str = "/"

		parse : List(U8) -> PosixPath
		parse = |bytes| if (is_absolute_posix(bytes)) Absolute(drop_until(bytes, |c| c.is_eq(PosixPath.sep)).prepend(PosixPath.sep)) else Relative(bytes)

		join : List(Path) -> PosixPath
		join = |paths| {
			posix_paths = paths.map(
				|p| match p {
					Parts(par) => join(par.map(|str| Posix(parse(str.to_utf8()))))
					Posix(pos) => pos
					_ => crash "can not happen"
				},
			)
			actual_paths = match posix_paths.find_last_index(|a| a.is_absolute()) {
				Ok(idx) => posix_paths.drop_first(idx)
				Err(NotFound) => posix_paths
			}
			parse(concat_with(actual_paths.map(|p| p.to_raw()), PosixPath.sep))
		}
		expect join(["/some/dir", "/absolute"]) == "/absolute"
		expect join(["/etc", "/bin/sh"]) == "/bin/sh"

		is_absolute : PosixPath -> Bool
		is_absolute = |path|
			match path {
				Absolute(_) => True
				_ => False
			}

		is_relative : PosixPath -> Bool
		is_relative = |path|
			match path {
				Relative(_) => True
				_ => False
			}

		to_raw : PosixPath -> List(U8)
		to_raw = |path|
			match path {
				Absolute(p) => p
				Relative(p) => p
			}

		display : PosixPath -> Str
		display = |path| match path {
			Absolute(p) => Str.from_utf8_lossy(p)
			Relative(p) => Str.from_utf8_lossy(p)
		}

	}

}

is_absolute_posix : List(U8) -> Bool
is_absolute_posix = |path| path.len() > 0 and path.get(0).catch(|_| crash "can not happen", |p| p) == PosixPath.sep
expect is_absolute_posix("".to_utf8()) == False
expect is_absolute_posix("/home/foo".to_utf8()) == True
expect is_absolute_posix("/home/foo/..".to_utf8()) == True
expect is_absolute_posix("bar/".to_utf8()) == False
expect is_absolute_posix("./baz".to_utf8()) == False

concat_with : List(List(U8)), U8 -> List(U8) # todo: implement this actually
concat_with = |paths, sep| Str.join_with(paths.map(|a| Str.from_utf8_lossy(a)), sep.to_str()).to_utf8()

str_to_utf16 : Str -> List(U16)
str_to_utf16 = |str| utf8_to_utf16(Str.to_utf8(str), [])

utf16_to_utf8 : List(U16), List(U8), U64 -> Try(List(U8), [InvalidUtf16(U64)])
utf16_to_utf8 = |remaining, out, index|
	match remaining {
		[] => Ok(out)

		[high, low, .. as rest] if is_high_surrogate(high) and is_low_surrogate(low) => {
			high_bits = U32.shl_wrap(U16.to_u32(high) - 0xD800, 10)
			low_bits = U16.to_u32(low) - 0xDC00
			code_point = 0x10000 + high_bits + low_bits

			utf16_to_utf8(rest, append_code_point_utf8(out, code_point), index + 2)
		}

		[unit, ..] if is_surrogate(unit) => Err(InvalidUtf16(index))

		[unit, .. as rest] =>
			utf16_to_utf8(rest, append_code_point_utf8(out, U16.to_u32(unit)), index + 1)
	}

drop_until : List(item), (item -> Bool) -> List(item)
drop_until = |items, predicate|
	match items {
		[] => []
		[head, .. as tail] if predicate(head) => drop_until(tail, predicate)
		list => list
	}
expect drop_until(["/", "/", "/", "a", "/", "b"], |s| s.is_eq("/")) == ["a", "/", "b"]
expect drop_until("///a/b".to_utf8(), |c| c.is_eq('/')) == "a/b".to_utf8()

append_code_point_utf8 : List(U8), U32 -> List(U8)
append_code_point_utf8 = |out, code_point|
	if code_point < 0x80 {
		out.append(U32.to_u8_wrap(code_point))
	} else if code_point < 0x800 {
		out.append(U32.to_u8_wrap(0xC0 + U32.shr_wrap(code_point, 6)))
			.append(U32.to_u8_wrap(0x80 + U32.bitwise_and(code_point, 0x3F)))
	} else if code_point < 0x10000 {
		out.append(U32.to_u8_wrap(0xE0 + U32.shr_wrap(code_point, 12)))
			.append(U32.to_u8_wrap(0x80 + U32.bitwise_and(U32.shr_wrap(code_point, 6), 0x3F)))
			.append(U32.to_u8_wrap(0x80 + U32.bitwise_and(code_point, 0x3F)))
	} else {
		out.append(U32.to_u8_wrap(0xF0 + U32.shr_wrap(code_point, 18)))
			.append(U32.to_u8_wrap(0x80 + U32.bitwise_and(U32.shr_wrap(code_point, 12), 0x3F)))
			.append(U32.to_u8_wrap(0x80 + U32.bitwise_and(U32.shr_wrap(code_point, 6), 0x3F)))
			.append(U32.to_u8_wrap(0x80 + U32.bitwise_and(code_point, 0x3F)))
	}

is_high_surrogate : U16 -> Bool
is_high_surrogate = |unit| unit >= 0xD800 and unit <= 0xDBFF

is_low_surrogate : U16 -> Bool
is_low_surrogate = |unit| unit >= 0xDC00 and unit <= 0xDFFF

is_surrogate : U16 -> Bool
is_surrogate = |unit| unit >= 0xD800 and unit <= 0xDFFF

utf16_to_utf8_lossy : List(U16) -> List(U8)
utf16_to_utf8_lossy = |u16s| utf16_to_utf8_lossy_help(u16s, [])

utf16_to_utf8_lossy_help : List(U16), List(U8) -> List(U8)
utf16_to_utf8_lossy_help = |remaining, out|
	match remaining {
		[] => out

		[high, low, .. as rest] if is_high_surrogate(high) and is_low_surrogate(low) => {
			high_bits = U32.shl_wrap(U16.to_u32(high) - 0xD800, 10)
			low_bits = U16.to_u32(low) - 0xDC00
			code_point = 0x10000 + high_bits + low_bits

			utf16_to_utf8_lossy_help(rest, append_code_point_utf8(out, code_point))
		}

		[unit, .. as rest] if is_surrogate(unit) =>
			utf16_to_utf8_lossy_help(rest, append_code_point_utf8(out, 0xFFFD))

		[unit, .. as rest] =>
			utf16_to_utf8_lossy_help(rest, append_code_point_utf8(out, U16.to_u32(unit)))
	}

utf8_to_utf16 : List(U8), List(U16) -> List(U16)
utf8_to_utf16 = |remaining, out|
	match remaining {
		[] => out

		[byte, .. as rest] if byte < 0x80 =>
			utf8_to_utf16(rest, out.append(U8.to_u16(byte)))

		[byte1, byte2, .. as rest] if byte1 < 0xE0 => {
			top = U32.shl_wrap(U8.to_u32(U8.bitwise_and(byte1, 0x1F)), 6)
			bottom = U8.to_u32(U8.bitwise_and(byte2, 0x3F))
			code_point = U32.bitwise_or(top, bottom)

			utf8_to_utf16(rest, out.append(U32.to_u16_wrap(code_point)))
		}

		[byte1, byte2, byte3, .. as rest] if byte1 < 0xF0 => {
			top = U32.shl_wrap(U8.to_u32(U8.bitwise_and(byte1, 0x0F)), 12)
			middle = U32.shl_wrap(U8.to_u32(U8.bitwise_and(byte2, 0x3F)), 6)
			bottom = U8.to_u32(U8.bitwise_and(byte3, 0x3F))
			code_point = U32.bitwise_or(U32.bitwise_or(top, middle), bottom)

			utf8_to_utf16(rest, out.append(U32.to_u16_wrap(code_point)))
		}

		[byte1, byte2, byte3, byte4, .. as rest] => {
			top = U32.shl_wrap(U8.to_u32(U8.bitwise_and(byte1, 0x07)), 18)
			middle1 = U32.shl_wrap(U8.to_u32(U8.bitwise_and(byte2, 0x3F)), 12)
			middle2 = U32.shl_wrap(U8.to_u32(U8.bitwise_and(byte3, 0x3F)), 6)
			bottom = U8.to_u32(U8.bitwise_and(byte4, 0x3F))
			upper = U32.bitwise_or(U32.bitwise_or(top, middle1), middle2)
			code_point = U32.bitwise_or(upper, bottom)

			high = U32.to_u16_wrap(0xD800 + U32.shr_wrap(code_point - 0x10000, 10))
			low = U32.to_u16_wrap(0xDC00 + U32.bitwise_and(code_point - 0x10000, 0x3FF))

			utf8_to_utf16(rest, out.append(high).append(low))
		}

		_ => {
			crash "A Str contained invalid UTF-8. This should never happen."
		}
	}
