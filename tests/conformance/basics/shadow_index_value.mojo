@fieldwise_init
struct Cell(Movable):
    var keep: Bool

    def __getitem__(self, value: Bool) -> Bool:
        return self.keep or value

def main():
    var List = Cell(False)
    print(List[True], List[False])
    if True:
        var List = range(5)
        var i = 1
        print(List[1], List[i + 1])
    print(List[True])
