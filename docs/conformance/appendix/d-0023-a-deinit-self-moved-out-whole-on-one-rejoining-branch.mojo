@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C

    def other(deinit self):
        print("other")

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)

    def get(deinit self, c: Bool):    # W's fields a: C, then b: C; W's
        if c:                         # __deinit__ prints wdrop and both ids,
            self^.other()             # C prints drop and its id when destroyed
        else:
            print("no", self.b.id)
        print("tail")


def main():
    var w = W(C(1), C(2))
    w^.get(False)
