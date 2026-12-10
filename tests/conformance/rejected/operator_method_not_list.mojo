@fieldwise_init
struct BL(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> List[Int]:
        print("boolk", self.n)
        if self.n != 0:
            return [1]
        return []


def main():
    var s = BL(1)
    print(not s)
