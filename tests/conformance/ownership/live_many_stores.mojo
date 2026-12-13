struct C(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("drop", self.v)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^


def field_ref_case():
    var w = W(C(10), C(20))
    w.a = C(15)
    ref x = w
    x.a = C(x.a.v + 30)
    print(x.b.v)


def indexed_case():
    var w = W(C(10), C(20))
    w.a = C(15)
    var xs: List[Int] = [1, 2]
    xs[0] = w.b.v
    print(xs[0])


def same_word_case():
    var w = W(C(10), C(20))
    w.a = C(15)
    w.a = C(w.a.v + 1)
    print(w.a.v, w.b.v)


def replaced_case():
    var w = W(C(10), C(20))
    w.a = C(15)
    print(w.a.v)
    w.a = C(30)
    w.b = C(w.a.v)
    print(w.b.v)


def main():
    field_ref_case()
    indexed_case()
    same_word_case()
    replaced_case()
