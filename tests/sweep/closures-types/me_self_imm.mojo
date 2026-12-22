@fieldwise_init
struct Me:
    var n: Int

    def a(self):
        def f() {imm self}:
            print("a", self.n)
        f()

    def b(mut self):
        def f() {mut self}:
            self.n += 1
        f()

    def c(deinit self):
        def f() {imm self}:
            print("c", self.n)
        f()


def main():
    var m = Me(3)
    m.a()
    m.b()
    print(m.n)
    m^.c()
