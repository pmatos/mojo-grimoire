@fieldwise_init
struct T(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("del T", self.id)


def f() -> T:       # T is Movable, not ImplicitlyCopyable
    var r = T(7)
    return r


def main():
    var t = f()
    print(t.id)
