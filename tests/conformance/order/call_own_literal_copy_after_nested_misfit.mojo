@fieldwise_init
struct NC(Movable):
    var k: Int

    def __eq__(self, o: List[Int]) -> Bool:
        return True


def main():
    var t = True
    var i = 1
    var bs: List[Bool] = [False]
    var nc = NC(1)
    print(3 + (t == [nc]))
