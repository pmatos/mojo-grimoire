from std.io import FileDescriptor

def main() raises:
    var f = open("a.txt", "w")
    var g = open("a.txt", "rw")
    var c = FileDescriptor(copy_borrowed=f)
    print("hello", end="", file=c, flush=True)
    try:
        _ = f.seek(0)
        f.write("F")
        _ = g.seek(1)
        g.write("G")
    except e:
        print(e)
    c^.close()
    f^.close()
    print(g.read())
    g^.close()
    print(open("a.txt", "r").read())
