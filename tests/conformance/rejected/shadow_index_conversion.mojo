@fieldwise_init
struct Cell(Movable):
    var keep: Bool

    def __getitem__(self, value: Bool) -> Bool:
        return self.keep

def main():
    var List = Cell(False)
    var Array = range(2)
    var x: Array[List[2], 1]
