struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Copyable):
    var a: C
    var b: C

    def bumped(self) -> W:
        return W(C(self.a.id + 100), C(self.b.id + 100))


def merge(w: W) -> W:
    return W(C(w.a.id + 200), C(w.b.id + 200))


def f():
    var w = W(C(1), C(2))
    print(w.a.id)
    w.a = C(3)
    print("mid")
    w = w.bumped()


def g():
    var w = W(C(11), C(12))
    print(w.a.id)
    w.a = C(13)
    print("mid")
    w = merge(w)


def main():
    f()
    print("--")
    g()
