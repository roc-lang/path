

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
						Parts(parts) => parts
						_ => crash "can not happen"
					},
				).join(),
			)
		}

		windows : List(U16) -> Try(Path, [InvalidUtf16(U64)])
		windows = |u16_s| Ok(Windows(WindowsPath.u16s(u16_s)?))

		posix : List(U8) -> Path
		posix = |b| Posix(PosixPath.bytes(b))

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

		display : Path -> Str
		display = |path|
			match path {
				Parts(parts) => Str.join_with(parts, PosixPath.sep_str)
				_ => crash "todo"
			}

		to_raw : Path -> [Posix(List(U8)), Windows(List(U16))]
		to_raw = |path|
			match path {
				Parts(_) => crash "need to provide atleast one path of type windows or posix"
				Posix(posix_path) => Posix(posix_path.to_raw())
				Windows(windows_path) => Windows(windows_path.to_raw())
			}

		from_raw : [Posix(List(U8)), Windows(List(U16))] -> Try(Path, [InvalidUtf16(U64)])
		from_raw = |path|
			match path {
				Posix(bytes) => Ok(posix(bytes))
				Windows(u16_s) => windows(u16_s)
			}

		is_eq : _
	}

	# https://ziglang.org/documentation/master/std/#std.fs.path.WindowsPath2
	WindowsPath := {
		kind : [UncAbsolute, DriveAbsolute],
		root : List(U8),
	}.{
		sep : U8
		sep = '\\'

		str : Str -> PosixPath
		str = |s| { kind: Relative, root: s.to_utf8() }

		u16s : List(U16) -> Try(WindowsPath, [InvalidUtf16(U64)])
		u16s = |u16_s| Ok({ kind: UncAbsolute, root: utf16_to_utf8(u16_s, [], 0)? })

		join : List(Path) -> WindowsPath
		join = |_| crash "todo"

		to_raw : WindowsPath -> List(U16)
		to_raw = |path| utf8_to_utf16(path.root, [])
	}

	PosixPath := {
		kind : [Absolute, Relative],
		root : List(U8),
		# or: Absolute(List(U8)) and Relative(List(U8))
	}.{
		sep : U8
		sep = '/'

		sep_str : Str
		sep_str = "/"

		str : Str -> PosixPath
		str = |s| { kind: Relative, root: s.to_utf8() }

		bytes : List(U8) -> PosixPath
		bytes = |b| { kind: Relative, root: b }

		join : List(Path) -> PosixPath
		join = |_| crash "todo"

		to_raw : PosixPath -> List(U8)
		to_raw = |path| path.root
	}

}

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
