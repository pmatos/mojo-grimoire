def main() raises:
    var f = open("a.txt", "rw")
    f.write("abcdef")
    _ = f.seek(1)
    print("XY", end="", flush=True, file=f)
    print(f.seek(0, 1))
    f.write("Z")
    _ = f.seek(0)
    print(f.read())
