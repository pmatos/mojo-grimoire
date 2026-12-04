# Code after a return

After a return, or after both arms return, the suffix retains name and type
checking. No ownership state reaches it, so reading a formerly live or
blank slot there causes no uninitialized-use error. With a continuing
branch, flow checks apply to its state as usual (#38).
