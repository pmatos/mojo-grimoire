from std.sys import stderr

def main() raises:
    var f = open("a.txt", "w")
    f.write("abcdef\n")
    f^.close()
    RawFileDescriptor(1).close()
    var g = open("a.txt", "rw")
    print("X", end="", flush=True)
    print("Y")
    _ = g.seek(0)
    print("Z")
