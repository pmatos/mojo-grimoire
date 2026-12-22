def f(a: Int, mut b: Int, var c: Int, ref d: Int):
    def g() {imm}:
        print(a, b, c, d)
    g()
    def h() {mut b, mut c}:
        b += 1
        c += 1
    h()
    print(b, c)


def main():
    var x = 1
    var y = 2
    f(1, x, 3, y)
    print(x)
