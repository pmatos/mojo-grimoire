@fieldwise_init
struct S(Movable):
    var x: Int

    def __bool__(self) -> Bool:
        return self.x > 0


def main():
    if S(1):
        print(1)
