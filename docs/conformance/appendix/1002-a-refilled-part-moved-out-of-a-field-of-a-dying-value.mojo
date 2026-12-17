@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct In(Movable):
    var x: C
    var y: C


def take(var c: C):
    print("take", c.id)


@fieldwise_init
struct V(Movable):
    var a: In
    var b: C

    def m(deinit self):    # fields a: In (x: C, y: C), then b: C
        print("x", self.a.x.id)
        self.a.x = C(9)
        take(self.a.x^)
        print("tail", self.b.id)


def main():
    var v = V(In(C(1), C(2)), C(3))
    v^.m()
