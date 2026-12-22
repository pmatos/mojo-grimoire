def ap[f: def(Int) thin -> Int]() -> Int:
    return f(1)


def main():
    var x = 1
    def g(i: Int) {imm} -> Int:
        return i + x
    print(ap[g]())
