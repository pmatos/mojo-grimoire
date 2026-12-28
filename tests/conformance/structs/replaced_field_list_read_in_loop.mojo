@fieldwise_init
struct Row(Movable):
    var cells: List[Int]


@fieldwise_init
struct Table(Movable):
    var row: Row


def main():
    var t = Table(Row([1, 2, 3]))
    for i in range(3):
        print(t.row.cells[i])
    t.row = Row([4, 5])
    print(len(t.row.cells))
