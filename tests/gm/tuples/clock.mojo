def split_time(seconds: Int) -> Tuple[Int, Int, Int]:
    var hours = seconds // 3600
    var minutes = seconds // 60 % 60
    return (hours, minutes, seconds % 60)


def main():
    var elapsed = split_time(7325)
    print(elapsed[0], elapsed[1], elapsed[2])
    var hours, minutes, seconds = split_time(3599)
    print(hours, minutes, seconds)
