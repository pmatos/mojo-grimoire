@fieldwise_init
struct Tag(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def consume(var first: Tag, second: Int):
    print("called", first.n, second)


def fail() raises -> Int:
    raise "oops"


def main():
    try:
        consume(Tag(9), fail())
    except err:
        print("caught", err)
    print("after")
