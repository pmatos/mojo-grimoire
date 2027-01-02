from std.io import FileDescriptor

def main() raises:
    var f = open("a.txt", "rw")
    f.write("abcdef")
    _ = f.seek(2)
    var c = FileDescriptor(copy_borrowed=f)
    print(end="", flush=True, file=c)
    c^.close()
    print(f.seek(0, 1))
    _ = f.seek(0)
    f.write("Z")
    _ = f.seek(0)
    print(f.read())
