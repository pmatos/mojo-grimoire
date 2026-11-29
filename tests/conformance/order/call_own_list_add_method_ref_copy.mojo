struct H:
    var l: List[Int]

    def __init__(out self):
        self.l = [3]

    def get(ref self) -> ref [self] List[Int]:
        return self.l


def main():
    var xs: List[Int] = [1]
    var h = H()
    print(len(xs + h.get()))
