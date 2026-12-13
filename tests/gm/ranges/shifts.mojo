def main():
    var morning = range(6, 12, 2)
    var evening = range(20, 16, -1)
    var hours = List[Int](morning)
    print(len(morning), len(evening))
    for hour in evening:
        hours.append(hour)
    print(hours)
    for hour in morning:
        print("start", hour)
