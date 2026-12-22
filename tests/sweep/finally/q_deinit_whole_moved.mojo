@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


@fieldwise_init
struct S(Movable):
    var w: W

    def into(deinit self) -> Int:
        try:
            return 4
        finally:
            print("fin")
            self = S(W(5))
            use(self.w)


def main():
    var s = S(W(1))
    print("got", s^.into())
    print("end")
