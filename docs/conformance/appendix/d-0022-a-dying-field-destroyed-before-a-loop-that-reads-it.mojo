@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C

    def __deinit__(deinit self):    # W's fields a: C, then b: C;
                                    # C prints `drop` and its id when destroyed
        var i = 0
        while i < 2:
            print("loop", self.a.id, i)
            i += 1
        print("after", self.b.id)


def main():
    var w = W(C(1), C(2))
    print(w.b.id)
