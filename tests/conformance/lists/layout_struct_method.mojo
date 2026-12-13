@fieldwise_init
struct Packet(Movable):
    var flag: Bool
    var items: List[Int]
    var ready: Bool

    def byte_length(self) -> Int:
        return len(self.items) * 8


def main():
    var packets: List[Packet] = [Packet(True, [1, 2], False)]
    print(len(packets), packets[0].byte_length())
    packets[0].items.append(3)
    print(len(packets), packets[0].byte_length())
