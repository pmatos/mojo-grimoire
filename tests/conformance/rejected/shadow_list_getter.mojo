@fieldwise_init
struct S(Movable):
    var x: Int

    def __getitem__(self, i: Int) -> Int:
        return self.x + i


def main():
    var List = S(1)
    var x: List[Int]
    print(List.x)
