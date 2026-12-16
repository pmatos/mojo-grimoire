@fieldwise_init
struct T(ImplicitlyCopyable):
    var id: Int

    def __deinit__(deinit self):
        print("del T", self.id)


def f(b: T) -> T:       # T is ImplicitlyCopyable
    var r = T(7)
    return r


def main():
    var t = f(T(1))
    print(t.id)
