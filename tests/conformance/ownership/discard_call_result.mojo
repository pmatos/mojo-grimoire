struct Tok(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def __add__(self, other: Tok) -> Tok:
        print("add", self.id, other.id)
        return Tok(self.id + other.id)


def make(id: Int) -> Tok:
    print("make", id)
    return Tok(id)


def bump(t: Tok) -> Tok:
    return Tok(t.id + 10)


def main():
    _ = make(1)
    print("after make")
    var b = Tok(2)
    _ = bump(b)
    print("after bump")
    var c = Tok(3)
    var d = Tok(4)
    _ = c + d
    print("end")
