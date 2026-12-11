def never_taken() -> Bool:
    return False


struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Copyable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def reset(mut self, k: Int):
        print("in", self.a.id)
        print("mid")
        self.a = C(k)
        print("set", self.a.id)


struct N(Movable):
    var w: W
    var k: Int

    def __init__(out self, var w: W, k: Int):
        self.w = w^
        self.k = k


def pick(ref x: C, ref y: C) -> ref [x] C:
    return x


def bump(c: C) -> C:
    return C(c.id + 100)


def take(var c: C) -> C:
    print("took", c.id)
    return C(c.id + 1)


def f(var w: W):
    var i = 0
    print("go", w.a.id)
    while i < 2:
        if never_taken(): continue
        print("it")
        if i == 1:
            w.a = C(10 + i)
        i += 1
    print("end", w.b.id)


def main():
    f(W(C(1), C(2)))
