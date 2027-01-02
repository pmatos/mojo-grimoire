def main() raises:
    var f = open("a.txt", "w")
    var r = RawFileDescriptor(f)
    print("hello", file=f, flush=True)
    _ = f.seek(1)
    r.write_string("Y")
    print(f.seek(0, 1))
    f^.close()
    print(open("a.txt", "r").read())
