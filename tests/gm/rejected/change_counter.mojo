def advance(mut cursor: Int):
    cursor += 2


def main():
    var blocks = 4
    for i in range(blocks):
        if i == 1:
            advance(i)
        print(i)
