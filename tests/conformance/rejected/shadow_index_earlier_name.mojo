@fieldwise_init
struct Cell(Movable):
    var keep: Bool

    def __getitem__(self, value: Bool) -> Bool:
        return self.keep

def main():
    var List = Cell(False)
    var Array = range(2)
    print(undeclared)
    var x: Array[List[True], 1]
