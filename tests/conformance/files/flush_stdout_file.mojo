from std.io import FileDescriptor
from std.sys import stdout, stderr
from std.os import SEEK_CUR

def main() raises:
    RawFileDescriptor(1).close()
    var f = open("a.txt", "rw")
    print("hello", flush=True)
    _ = f.seek(0)
    print("J")
    print("position", f.seek(0, SEEK_CUR), file=stderr)
    f^.close()
