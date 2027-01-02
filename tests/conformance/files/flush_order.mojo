def say(n: Int) -> Bool:
    print("say", n)
    return n == 1

def main() raises:
    var f = open("a.txt", "rw")
    f.write("abcdef")
    _ = f.seek(0)
    print("X", flush=say(1), end="", file=f)
    _ = f.seek(0)
    print("Y", file=f, end="", flush=say(2))
    _ = f.seek(0)
    print(f.read())
