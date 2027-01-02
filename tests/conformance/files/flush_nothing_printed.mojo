def main() raises:
    var f = open("a.txt", "rw")
    f.write("abc")
    print(end="", flush=True, file=BorrowedFileDescriptor(f))
    _ = f.seek(0)
    f.write("X")
    _ = f.seek(0)
    print(f.read())
