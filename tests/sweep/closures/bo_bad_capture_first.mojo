struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def main():
    var x = M(3)

    def f() {var x}:
        print("f")

    def g() {imm}:
        f()

    print("end")
