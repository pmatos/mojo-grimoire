@fieldwise_init
struct Record(Movable):
    var key: Int

    def __del__(deinit self):
        print("drop", self.key)


def main():
    for row in range(2):
        var group = Record(20 + row)
        for col in range(3):
            var item = Record(col)
            if row == 1:
                break
            if col < 2:
                continue
            print(group.key, item.key)
        print("row", row)
