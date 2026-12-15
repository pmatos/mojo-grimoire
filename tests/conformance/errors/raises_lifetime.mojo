@fieldwise_init
struct Token(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def main():
    var x = Token(7)
    try:
        raise "hello"
    except e:
        print(x.n, e)
    finally:
        print(x.n)
    var y = Token(9)
    try:
        print(y.n)
    finally:
        print(y.n)
