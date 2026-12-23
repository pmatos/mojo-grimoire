@fieldwise_init
struct T(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def first(p: Optional[T], q: T):
    print("first")


def last(p: T, q: Optional[T]):
    print("last")


def two(p: Optional[T], q: Optional[T], r: T):
    print("two")


def main():
    first(T(1), T(2))
    last(T(1), T(2))
    two(T(1), T(2), T(3))
    first(Optional(T(1)), T(2))
