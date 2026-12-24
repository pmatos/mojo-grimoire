def main():
    var x = 1

    def f() {mut x}:
        x += 1

    def g() {imm x, imm f}:
        x = 5
        f()

    g()
    print(x)
