struct B:
    def m(self):
        pass

    def m(self):
        pass


struct ZzRes(Movable):
    var id: Int


struct ZzBad(Copyable):
    var r: ZzRes


def main():
    print(1)
