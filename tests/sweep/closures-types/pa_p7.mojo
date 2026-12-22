def ap(f: def() thin):
    f()


def main():
    var x = 1
    def g() {imm}:
        print("g", x)
    ap(g)
    print("end")
