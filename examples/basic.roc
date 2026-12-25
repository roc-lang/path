app [main!] {
	path: "../package/main.roc",
}

import path.Path

quoted_path : Path
quoted_path = "config.txt"

main! = |_| {
	_ = Path.posix("igjwsugsudshd/sudhsuhd/suhds")
	_ = Path.windows("C:\\sdojsds\\system32\\whatever")
	file_path = Path.join(["src", "main.roc"])
	echo!("${Path.display(file_path)}\n")
	Ok({})
}
