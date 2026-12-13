@fieldwise_init
struct P(TrivialRegisterPassable):
    var n: Int

    def f(mut self) -> ref [self] P:
        return self


def main():
    print(1)
