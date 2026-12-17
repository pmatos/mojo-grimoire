@fieldwise_init
struct C(ImplicitlyCopyable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def f(var w: W):            # W holds two C, a and b; C prints its id when destroyed
    var i = 0
    while i < 2:
        w.a = C(10 + i)
        print("it", w.a.id)
        i += 1
    print("end")


def main():
    f(W(C(1), C(2)))
