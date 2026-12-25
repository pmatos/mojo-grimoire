def main():
    var xs: List[Int] = [1, 2]

    def f() {mut xs}:
        xs.append(3)

    def g(n: Int) {imm xs, imm f} -> Int:
        print(len(xs))
        f()
        return len(xs) + n

    print(g(10))
    print(g(20))
