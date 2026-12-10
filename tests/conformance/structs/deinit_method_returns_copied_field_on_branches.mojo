struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def eaten(deinit self):
        print("eaten", self.id)

    def bump(mut self):
        self.id += 100



struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)

    def get(deinit self, k: Int) -> C:
        print("get")
        if k > 0:
            return self.b
        return self.a


def main():
    var w = W(C(1), C(2))
    var a = w^.get(1)
    print("got", a.id)
    var u = W(C(3), C(4))
    var b = u^.get(0)
    print("got", b.id)
