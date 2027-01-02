from std.io import FileDescriptor

def main() raises:
    var f = open("a.txt", "rw")
    print("hello", end="", file=f)
    _ = f.seek(0)
    f.write("J")
    print(end="", file=f, flush=True)
    _ = f.seek(0)
    f.write("X")
    _ = f.seek(0)
    print(f.read())
    f^.close()
