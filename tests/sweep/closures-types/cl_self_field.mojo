struct P:
    var a: Int
    def __init__(out self):
        self.a = 1
    def go(mut self):
        def f() {mut self}:
            self.a += 1
        f()
        def g() {imm self.a}:
            print(self.a)
        g()


def main():
    var p = P()
    p.go()
