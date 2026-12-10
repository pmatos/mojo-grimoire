def f(x: List[S]):
    pass


struct T:
    var y: Nope


struct S(Movable):
    var x: Int

    def __del__(deinit self):
        pass

    def __del__(deinit self):
        pass


def main():
    print(1)
