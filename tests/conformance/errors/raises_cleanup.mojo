@fieldwise_init
struct Token(Movable):
    var n: Int

    def __del__(deinit self):
        print("drop", self.n)


def fail() raises:
    raise "bad"


def main():
    try:
        var t = Token(5)
        fail()
        print(t.n)
    except err:
        print(err)
    finally:
        print(4)
