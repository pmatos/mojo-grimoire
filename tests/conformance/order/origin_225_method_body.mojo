struct P(Movable):
    var n: Int

    def f(self, mut x: Int) -> ref [x] Int:
        self.bad(1)
        return x

    def bad(self, x: Nope):
        pass


def main():
    print(1)
