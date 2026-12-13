struct C(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct V(Movable):
    var a: C
    var b: C

    def __init__(out self, k: Int):
        if k > 0:
            if k < 2:
                self.a = C(1)
                print("a", self.a.id)
        self.b = C(3)
        print("mid")
        self.a = C(4)
        print("init end")


def main():
    var x = V(1)
    print("made", x.a.id)
    var y = V(2)
    print("made", y.a.id)
