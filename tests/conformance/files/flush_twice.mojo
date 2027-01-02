def main() raises:
    var f = open("a.txt", "rw")
    f.write("abcdef")
    _ = f.seek(1)
    print(end="", flush=True, file=f)
    print(f.seek(0, 1))
    _ = f.seek(1)
    print(end="", flush=True, file=f)
    print(f.seek(0, 1), f.read())
