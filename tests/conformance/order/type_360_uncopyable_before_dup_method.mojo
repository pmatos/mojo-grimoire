struct ZzRes(Movable):
    var id: Int


struct ZzBad(Copyable):
    var r: ZzRes


struct B:
    def m(self):
        pass

    def m(self):
        pass


def main():
    print(1)
