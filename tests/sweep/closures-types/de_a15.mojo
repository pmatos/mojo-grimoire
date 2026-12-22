def ap[F: def(Int) -> Int](f: F) -> Int:
    return f(1)


def main():
    var x = 5
    def g(a: Int) {imm} -> Int:
        return a + x
    print(ap(g))
