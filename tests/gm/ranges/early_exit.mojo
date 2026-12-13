def next_block(start: Int, size: Int) -> Int:
    for position in range(start, 1000000000):
        if position % size == 0:
            return position
    return -1


def main():
    print(next_block(12345, 256))
    print(next_block(512, 64))
    print(next_block(999999999, 512))
