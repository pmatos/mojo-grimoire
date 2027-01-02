def main() raises:
    var f = open("a.txt", "w")
    print("abc", end="", file=f, flush=True)
    var g = open("a.txt", "w")
    f.write("de")
    g.write("G")
    f.write("f")
    g^.close()
    f^.close()
