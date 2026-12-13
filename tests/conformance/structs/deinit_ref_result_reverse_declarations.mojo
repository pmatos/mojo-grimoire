struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


def pick(c: Bool, ref a: C, ref b: C) -> ref[a, b] C:
    if c:
        return a
    return b


struct W(Movable):
    var z: C
    var b: C

    def __init__(out self, var z: C, var b: C):
        self.z = z^
        self.b = b^

    def __deinit__(deinit self):
        ref r = pick(True, self.z, self.b)
        print("r", r.id)


def main():
    var w = W(C(4), C(3))
    print("made", w.b.id)
    print("end")
