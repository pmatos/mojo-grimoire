@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


def main():
    var o = T(4)        # T is ImplicitlyCopyable and prints when destroyed
    o = o
    print(o.n)
